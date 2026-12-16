import OysterCoupons
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterPriceSet002OKc6144 : Span ticket 6144 6528:=spanProof ticket 6144 384 (by decide +kernel)
theorem OysterPriceSet002OKc6528 : Span ticket 6528 6912:=spanProof ticket 6528 384 (by decide +kernel)
theorem OysterPriceSet002OKc6912 : Span ticket 6912 7296:=spanProof ticket 6912 384 (by decide +kernel)
theorem OysterPriceSet002OKc7296 : Span ticket 7296 7680:=spanProof ticket 7296 384 (by decide +kernel)
theorem OysterPriceSet002OKc7680 : Span ticket 7680 8064:=spanProof ticket 7680 384 (by decide +kernel)
theorem OysterPriceSet002OKc8064 : Span ticket 8064 8448:=spanProof ticket 8064 384 (by decide +kernel)
theorem OysterPriceSet002OKc8448 : Span ticket 8448 8832:=spanProof ticket 8448 384 (by decide +kernel)
theorem OysterPriceSet002OKc8832 : Span ticket 8832 9216:=spanProof ticket 8832 384 (by decide +kernel)
theorem OysterPriceSet002OK : Span ticket 6144 9216:=(spanJoin (spanJoin (spanJoin OysterPriceSet002OKc6144 OysterPriceSet002OKc6528) (spanJoin OysterPriceSet002OKc6912 OysterPriceSet002OKc7296)) (spanJoin (spanJoin OysterPriceSet002OKc7680 OysterPriceSet002OKc8064) (spanJoin OysterPriceSet002OKc8448 OysterPriceSet002OKc8832)))
end K3.Oyster
