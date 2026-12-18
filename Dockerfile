# The whole environment in one image, for rerunning the work without installing anything else.
#
#   docker build -t creep-lean .
#   docker run --rm creep-lean                    # proofs, checks, tests, study and paper
#   docker run --rm creep-lean mise run proofs    # or any single task from mise.toml
#
# To keep the paper that a run builds, mount a folder and copy it out:
#
#   docker run --rm -v "$PWD/out:/out" creep-lean \
#     sh -c 'mise run paper && cp papers/topic1-elastic-follow-up/*.pdf /out/'
#
# The image is large: Docker reported 22.9 GB when it was last built. The biggest part is the
# prebuilt Mathlib library, which is what makes checking the proofs take minutes instead of
# hours; the Lean and Rust toolchains and the build of tabard account for most of the rest.
#
# BASE_IMAGE is an argument so that the build can be pointed at a mirror, or at a base image
# that carries a company proxy certificate. The versions of everything else come from
# mise.toml, lean/lean-toolchain, lean/lake-manifest.json and numerics/uv.lock.

# debian:13-slim as published on 18 December 2026, pinned by digest so the base cannot drift
ARG BASE_IMAGE=debian:13-slim@sha256:8aa5a7bf5a1955bddbe7d74fcdd0b91ab30e74362a8b73af672b0481b35b44a0
FROM ${BASE_IMAGE}

# git and curl fetch the tools; a C compiler and linker are needed to build tabard
RUN apt-get update \
 && apt-get install -y --no-install-recommends ca-certificates curl git build-essential \
 && rm -rf /var/lib/apt/lists/*

ENV MISE_VERSION=v2026.12.10
ENV PATH=/root/.local/share/mise/shims:/root/.local/bin:/root/.elan/bin:$PATH
RUN curl -fsSL https://mise.run | sh

WORKDIR /work

# Each layer below copies only the files that decide what it installs, so editing a proof or
# a Python file does not download Mathlib or rebuild tabard again.
COPY mise.toml ./
RUN mise trust --yes && mise install

COPY lean/lean-toolchain lean/lakefile.toml lean/lake-manifest.json lean/
RUN mise run setup:lean

COPY numerics/pyproject.toml numerics/uv.lock numerics/.python-version numerics/
RUN cd numerics && uv sync --locked --group paper --no-install-project

COPY . .
RUN mise run setup:python

CMD ["mise", "run", "reproduce"]
