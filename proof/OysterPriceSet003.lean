import OysterCoupons
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterPriceSet003OKc9216 : Span ticket 9216 9600:=spanProof ticket 9216 384 (by decide +kernel)
theorem OysterPriceSet003OKc9600 : Span ticket 9600 9984:=spanProof ticket 9600 384 (by decide +kernel)
theorem OysterPriceSet003OKc9984 : Span ticket 9984 10368:=spanProof ticket 9984 384 (by decide +kernel)
theorem OysterPriceSet003OKc10368 : Span ticket 10368 10752:=spanProof ticket 10368 384 (by decide +kernel)
theorem OysterPriceSet003OKc10752 : Span ticket 10752 11136:=spanProof ticket 10752 384 (by decide +kernel)
theorem OysterPriceSet003OKc11136 : Span ticket 11136 11520:=spanProof ticket 11136 384 (by decide +kernel)
theorem OysterPriceSet003OKc11520 : Span ticket 11520 11904:=spanProof ticket 11520 384 (by decide +kernel)
theorem OysterPriceSet003OKc11904 : Span ticket 11904 12288:=spanProof ticket 11904 384 (by decide +kernel)
theorem OysterPriceSet003OK : Span ticket 9216 12288:=(spanJoin (spanJoin (spanJoin OysterPriceSet003OKc9216 OysterPriceSet003OKc9600) (spanJoin OysterPriceSet003OKc9984 OysterPriceSet003OKc10368)) (spanJoin (spanJoin OysterPriceSet003OKc10752 OysterPriceSet003OKc11136) (spanJoin OysterPriceSet003OKc11520 OysterPriceSet003OKc11904)))
end K3.Oyster
