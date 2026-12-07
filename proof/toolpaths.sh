# Locates the two checkers, for verify.sh, prove_test.sh and opb_test.sh.
#   VPB: veripb (https://gitlab.com/MIAOresearch/software/VeriPB)
#   ISO: cake_pb_iso (https://gitlab.com/MIAOresearch/software/cakepb, in graph/)
# Set VPB and ISO to their paths, or put both on the PATH.
VPB=${VPB:-$(command -v veripb || echo veripb)}
ISO=${ISO:-$(command -v cake_pb_iso || echo cake_pb_iso)}
