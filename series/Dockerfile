# The whole environment in one image, for rerunning the work without installing anything else.
# Build it from the top of the repository:
#
#   docker build -f series/Dockerfile -t creep-series .
#   docker run --rm creep-series                       # everything, for every paper
#   docker run --rm creep-series mise run proofs       # or any single task from mise.toml
#
# To keep the papers that a run builds, mount a folder over the build folder:
#
#   docker run --rm -v "$PWD/out:/work/series/build" creep-series mise run papers
#
# The image is large, more than 20 GB. Most of it is the prebuilt Mathlib library, which makes
# checking the proofs take minutes instead of hours.
#
# BASE_IMAGE is an argument so that the build can be pointed at a mirror, or at a base image
# that carries a company proxy certificate. The versions of everything else come from
# mise.toml, lean-toolchain, lake-manifest.json and the uv.lock of each paper.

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

WORKDIR /work/series

# Lean and Mathlib come first, from the files that pin them, so that editing a proof or a
# paper does not download them again.
COPY series/mise.toml ./
RUN mise trust --yes && mise install
COPY series/lean-toolchain series/lakefile.toml series/lake-manifest.json ./
RUN mise run setup:lean

# The history is needed to compare each frozen paper with the commit it was frozen at.
COPY . /work
RUN mise run setup:python

CMD ["mise", "run", "reproduce"]
