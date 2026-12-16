import OysterCoupons
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterPriceSet011OKc33792 : Span ticket 33792 34176:=spanProof ticket 33792 384 (by decide +kernel)
theorem OysterPriceSet011OKc34176 : Span ticket 34176 34560:=spanProof ticket 34176 384 (by decide +kernel)
theorem OysterPriceSet011OKc34560 : Span ticket 34560 34944:=spanProof ticket 34560 384 (by decide +kernel)
theorem OysterPriceSet011OKc34944 : Span ticket 34944 35328:=spanProof ticket 34944 384 (by decide +kernel)
theorem OysterPriceSet011OKc35328 : Span ticket 35328 35712:=spanProof ticket 35328 384 (by decide +kernel)
theorem OysterPriceSet011OKc35712 : Span ticket 35712 36096:=spanProof ticket 35712 384 (by decide +kernel)
theorem OysterPriceSet011OKc36096 : Span ticket 36096 36480:=spanProof ticket 36096 384 (by decide +kernel)
theorem OysterPriceSet011OKc36480 : Span ticket 36480 36864:=spanProof ticket 36480 384 (by decide +kernel)
theorem OysterPriceSet011OK : Span ticket 33792 36864:=(spanJoin (spanJoin (spanJoin OysterPriceSet011OKc33792 OysterPriceSet011OKc34176) (spanJoin OysterPriceSet011OKc34560 OysterPriceSet011OKc34944)) (spanJoin (spanJoin OysterPriceSet011OKc35328 OysterPriceSet011OKc35712) (spanJoin OysterPriceSet011OKc36096 OysterPriceSet011OKc36480)))
end K3.Oyster
