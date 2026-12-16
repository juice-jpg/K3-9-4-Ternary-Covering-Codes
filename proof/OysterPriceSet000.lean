import OysterCoupons
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterPriceSet000OKc0 : Span ticket 0 384:=spanProof ticket 0 384 (by decide +kernel)
theorem OysterPriceSet000OKc384 : Span ticket 384 768:=spanProof ticket 384 384 (by decide +kernel)
theorem OysterPriceSet000OKc768 : Span ticket 768 1152:=spanProof ticket 768 384 (by decide +kernel)
theorem OysterPriceSet000OKc1152 : Span ticket 1152 1536:=spanProof ticket 1152 384 (by decide +kernel)
theorem OysterPriceSet000OKc1536 : Span ticket 1536 1920:=spanProof ticket 1536 384 (by decide +kernel)
theorem OysterPriceSet000OKc1920 : Span ticket 1920 2304:=spanProof ticket 1920 384 (by decide +kernel)
theorem OysterPriceSet000OKc2304 : Span ticket 2304 2688:=spanProof ticket 2304 384 (by decide +kernel)
theorem OysterPriceSet000OKc2688 : Span ticket 2688 3072:=spanProof ticket 2688 384 (by decide +kernel)
theorem OysterPriceSet000OK : Span ticket 0 3072:=(spanJoin (spanJoin (spanJoin OysterPriceSet000OKc0 OysterPriceSet000OKc384) (spanJoin OysterPriceSet000OKc768 OysterPriceSet000OKc1152)) (spanJoin (spanJoin OysterPriceSet000OKc1536 OysterPriceSet000OKc1920) (spanJoin OysterPriceSet000OKc2304 OysterPriceSet000OKc2688)))
end K3.Oyster
