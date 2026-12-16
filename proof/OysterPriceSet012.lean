import OysterCoupons
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterPriceSet012OKc36864 : Span ticket 36864 37248:=spanProof ticket 36864 384 (by decide +kernel)
theorem OysterPriceSet012OKc37248 : Span ticket 37248 37632:=spanProof ticket 37248 384 (by decide +kernel)
theorem OysterPriceSet012OKc37632 : Span ticket 37632 38016:=spanProof ticket 37632 384 (by decide +kernel)
theorem OysterPriceSet012OKc38016 : Span ticket 38016 38400:=spanProof ticket 38016 384 (by decide +kernel)
theorem OysterPriceSet012OKc38400 : Span ticket 38400 38784:=spanProof ticket 38400 384 (by decide +kernel)
theorem OysterPriceSet012OKc38784 : Span ticket 38784 39168:=spanProof ticket 38784 384 (by decide +kernel)
theorem OysterPriceSet012OKc39168 : Span ticket 39168 39552:=spanProof ticket 39168 384 (by decide +kernel)
theorem OysterPriceSet012OKc39552 : Span ticket 39552 39936:=spanProof ticket 39552 384 (by decide +kernel)
theorem OysterPriceSet012OK : Span ticket 36864 39936:=(spanJoin (spanJoin (spanJoin OysterPriceSet012OKc36864 OysterPriceSet012OKc37248) (spanJoin OysterPriceSet012OKc37632 OysterPriceSet012OKc38016)) (spanJoin (spanJoin OysterPriceSet012OKc38400 OysterPriceSet012OKc38784) (spanJoin OysterPriceSet012OKc39168 OysterPriceSet012OKc39552)))
end K3.Oyster
