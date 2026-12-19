# Pinned Lean toolchain for checking the proofs in this repository.
#
# Installs elan (Lean's toolchain manager, pinned by release) on a
# digest-pinned Ubuntu 24.04 image, then the Lean version named in
# lean-toolchain, so the checker can never change underneath the proofs.
# The image holds only the toolchain; the repository is mounted at /workdir
# and checked by check.sh. Lean has native builds for linux/amd64 and
# linux/arm64, so no --platform flag is needed.
#
# Check all proofs:
#   docker build -t minilang-lean .
#   docker run --rm -v "$PWD":/workdir minilang-lean
FROM ubuntu:24.04@sha256:224a1869083a311ef3f13648a154ba79832fbef6364d31493642ca03082da254

ARG ELAN_VERSION=v4.5.0

# tzdata provides /etc/localtime (set to UTC), which the base image lacks and
# the Lean language server's watchdog reads at startup: without it, the server
# exits with "Watchdog error: no such file or directory ... /etc/localtime".
RUN apt-get update \
 && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
      ca-certificates curl git tzdata \
 && rm -rf /var/lib/apt/lists/*

RUN curl -fsSL "https://github.com/leanprover/elan/releases/download/${ELAN_VERSION}/elan-$(uname -m)-unknown-linux-gnu.tar.gz" \
      | tar -xz -C /tmp \
 && /tmp/elan-init -y --no-modify-path --default-toolchain none \
 && rm /tmp/elan-init
ENV PATH=/root/.elan/bin:$PATH

COPY lean-toolchain /tmp/lean-toolchain
RUN elan toolchain install "$(cat /tmp/lean-toolchain)" \
 && elan default "$(cat /tmp/lean-toolchain)"

WORKDIR /workdir
CMD ["./check.sh"]
