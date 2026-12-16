import OysterCoupons
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterPriceSet006OKc18432 : Span ticket 18432 18816:=spanProof ticket 18432 384 (by decide +kernel)
theorem OysterPriceSet006OKc18816 : Span ticket 18816 19200:=spanProof ticket 18816 384 (by decide +kernel)
theorem OysterPriceSet006OKc19200 : Span ticket 19200 19584:=spanProof ticket 19200 384 (by decide +kernel)
theorem OysterPriceSet006OKc19584 : Span ticket 19584 19968:=spanProof ticket 19584 384 (by decide +kernel)
theorem OysterPriceSet006OKc19968 : Span ticket 19968 20352:=spanProof ticket 19968 384 (by decide +kernel)
theorem OysterPriceSet006OKc20352 : Span ticket 20352 20736:=spanProof ticket 20352 384 (by decide +kernel)
theorem OysterPriceSet006OKc20736 : Span ticket 20736 21120:=spanProof ticket 20736 384 (by decide +kernel)
theorem OysterPriceSet006OKc21120 : Span ticket 21120 21504:=spanProof ticket 21120 384 (by decide +kernel)
theorem OysterPriceSet006OK : Span ticket 18432 21504:=(spanJoin (spanJoin (spanJoin OysterPriceSet006OKc18432 OysterPriceSet006OKc18816) (spanJoin OysterPriceSet006OKc19200 OysterPriceSet006OKc19584)) (spanJoin (spanJoin OysterPriceSet006OKc19968 OysterPriceSet006OKc20352) (spanJoin OysterPriceSet006OKc20736 OysterPriceSet006OKc21120)))
end K3.Oyster
