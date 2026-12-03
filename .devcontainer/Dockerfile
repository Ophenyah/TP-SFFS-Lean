FROM mcr.microsoft.com/devcontainers/base:debian

# Version exacte de Lean 4 (doit correspondre au fichier lean-toolchain à la racine)
ARG LEAN_TOOLCHAIN=leanprover/lean4:v4.36.0

# Dépendances nécessaires pour décompresser les toolchains Lean 4
RUN apt-get update && apt-get install -y --no-install-recommends \
    curl \
    ca-certificates \
    git \
    xz-utils \
    zstd \
    && rm -rf /var/lib/apt/lists/*

# Installer elan et pré-télécharger la toolchain Lean 4 pour l'utilisateur vscode
USER vscode
WORKDIR /home/vscode

ENV ELAN_HOME="/home/vscode/.elan"
ENV PATH="/home/vscode/.elan/bin:${PATH}"

RUN curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y --default-toolchain none && \
    /home/vscode/.elan/bin/elan toolchain install "${LEAN_TOOLCHAIN}" && \
    /home/vscode/.elan/bin/elan default "${LEAN_TOOLCHAIN}"

# Exposer elan / lean / lake dans /usr/local/bin pour qu'ils soient toujours dans le PATH
USER root
RUN ln -sf /home/vscode/.elan/bin/* /usr/local/bin/
USER vscode

# Vérifier que elan, lean et lake fonctionnent même avec un PATH minimal
RUN env -i HOME=/home/vscode PATH=/usr/local/bin:/usr/bin:/bin elan --version && \
    env -i HOME=/home/vscode PATH=/usr/local/bin:/usr/bin:/bin lean --version && \
    env -i HOME=/home/vscode PATH=/usr/local/bin:/usr/bin:/bin lake --version
