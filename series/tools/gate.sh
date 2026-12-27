#!/bin/sh
# Runs gate.py from any folder, with a Python that is new enough. The hooks call it.
exec uv run --quiet --no-project --python '>=3.11' python "$(dirname "$0")/gate.py" "$@"
