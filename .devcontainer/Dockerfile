# Lean 4 development image for this Mathlib / blueprint project.
# Build from the repository root:
#   docker build -t lean4-webgoat-devcontainer -f .devcontainer/Dockerfile .

FROM mcr.microsoft.com/devcontainers/base:ubuntu-24.04

ARG DEBIAN_FRONTEND=noninteractive

SHELL ["/bin/bash", "-o", "pipefail", "-c"]

USER root

RUN apt-get update \
 && apt-get install -y --no-install-recommends \
    build-essential \
    ca-certificates \
    curl \
    dvisvgm \
    git \
    graphviz \
    just \
    latexmk \
    libgraphviz-dev \
    pkg-config \
    python3 \
    python3-dev \
    python3-pip \
    python3-venv \
    texlive-bibtex-extra \
    texlive-fonts-recommended \
    texlive-latex-base \
    texlive-latex-extra \
    texlive-latex-recommended \
    texlive-luatex \
    texlive-pictures \
    texlive-science \
    texlive-xetex \
    unzip \
    xz-utils \
 && rm -rf /var/lib/apt/lists/*

# Isolated Python environment for template scripts and leanblueprint.
RUN python3 -m venv /opt/lean-venv \
 && /opt/lean-venv/bin/pip install --no-cache-dir --upgrade pip \
 && /opt/lean-venv/bin/pip install --no-cache-dir leanblueprint \
 && chown -R vscode:vscode /opt/lean-venv

ENV ELAN_HOME=/opt/elan \
    LEAN_VENV=/opt/lean-venv \
    PATH="/opt/elan/bin:/opt/lean-venv/bin:${PATH}" \
    LANG=C.UTF-8 \
    LC_ALL=C.UTF-8

RUN mkdir -p /opt/elan/toolchains /home/vscode/.cache /opt/lean-seed \
 && chown -R vscode:vscode /opt/elan /home/vscode/.cache /opt/lean-seed

# Make elan and the project Python tools available in login and interactive shells.
RUN printf '%s\n' \
    'export ELAN_HOME=/opt/elan' \
    'export PATH="/opt/elan/bin:/opt/lean-venv/bin:$PATH"' \
    > /etc/profile.d/lean-path.sh \
 && chmod 644 /etc/profile.d/lean-path.sh \
 && printf '%s\n' \
    'export ELAN_HOME=/opt/elan' \
    'export PATH="/opt/elan/bin:/opt/lean-venv/bin:$PATH"' \
    >> /etc/bash.bashrc \
 && printf '%s\n' \
    'export ELAN_HOME=/opt/elan' \
    'export PATH="/opt/elan/bin:/opt/lean-venv/bin:$PATH"' \
    >> /home/vscode/.bashrc \
 && chown vscode:vscode /home/vscode/.bashrc

USER vscode
WORKDIR /home/vscode

RUN git config --global --add safe.directory '*' \
 && git config --global core.autocrlf input

RUN curl https://elan.lean-lang.org/elan-init.sh -sSf \
    | sh -s -- -y --no-modify-path --default-toolchain none \
 && elan --version \
 && mkdir -p /opt/elan/toolchains

COPY --chown=vscode:vscode lean-toolchain lakefile.toml lake-manifest.json Project.lean /opt/lean-seed/
COPY --chown=vscode:vscode Project /opt/lean-seed/Project

WORKDIR /opt/lean-seed

RUN toolchain="$(tr -d '[:space:]' < lean-toolchain)" \
 && elan toolchain install "${toolchain}" \
 && elan default "${toolchain}" \
 && lean --version \
 && lake --version

# Warm the Mathlib download cache used later by the mounted workspace.
RUN lake exe cache get || lake exe cache get \
 && lake build Project

RUN lean --version \
 && lake --version \
 && python3 --version \
 && command -v leanblueprint \
 && latexmk -v \
 && dot -V \
 && just --version \
 && elan --version

WORKDIR /home/vscode
