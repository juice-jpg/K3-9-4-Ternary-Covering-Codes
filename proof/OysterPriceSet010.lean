import OysterCoupons
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterPriceSet010OKc30720 : Span ticket 30720 31104:=spanProof ticket 30720 384 (by decide +kernel)
theorem OysterPriceSet010OKc31104 : Span ticket 31104 31488:=spanProof ticket 31104 384 (by decide +kernel)
theorem OysterPriceSet010OKc31488 : Span ticket 31488 31872:=spanProof ticket 31488 384 (by decide +kernel)
theorem OysterPriceSet010OKc31872 : Span ticket 31872 32256:=spanProof ticket 31872 384 (by decide +kernel)
theorem OysterPriceSet010OKc32256 : Span ticket 32256 32640:=spanProof ticket 32256 384 (by decide +kernel)
theorem OysterPriceSet010OKc32640 : Span ticket 32640 33024:=spanProof ticket 32640 384 (by decide +kernel)
theorem OysterPriceSet010OKc33024 : Span ticket 33024 33408:=spanProof ticket 33024 384 (by decide +kernel)
theorem OysterPriceSet010OKc33408 : Span ticket 33408 33792:=spanProof ticket 33408 384 (by decide +kernel)
theorem OysterPriceSet010OK : Span ticket 30720 33792:=(spanJoin (spanJoin (spanJoin OysterPriceSet010OKc30720 OysterPriceSet010OKc31104) (spanJoin OysterPriceSet010OKc31488 OysterPriceSet010OKc31872)) (spanJoin (spanJoin OysterPriceSet010OKc32256 OysterPriceSet010OKc32640) (spanJoin OysterPriceSet010OKc33024 OysterPriceSet010OKc33408)))
end K3.Oyster
