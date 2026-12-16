import OysterCoupons
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterPriceSet009OKc27648 : Span ticket 27648 28032:=spanProof ticket 27648 384 (by decide +kernel)
theorem OysterPriceSet009OKc28032 : Span ticket 28032 28416:=spanProof ticket 28032 384 (by decide +kernel)
theorem OysterPriceSet009OKc28416 : Span ticket 28416 28800:=spanProof ticket 28416 384 (by decide +kernel)
theorem OysterPriceSet009OKc28800 : Span ticket 28800 29184:=spanProof ticket 28800 384 (by decide +kernel)
theorem OysterPriceSet009OKc29184 : Span ticket 29184 29568:=spanProof ticket 29184 384 (by decide +kernel)
theorem OysterPriceSet009OKc29568 : Span ticket 29568 29952:=spanProof ticket 29568 384 (by decide +kernel)
theorem OysterPriceSet009OKc29952 : Span ticket 29952 30336:=spanProof ticket 29952 384 (by decide +kernel)
theorem OysterPriceSet009OKc30336 : Span ticket 30336 30720:=spanProof ticket 30336 384 (by decide +kernel)
theorem OysterPriceSet009OK : Span ticket 27648 30720:=(spanJoin (spanJoin (spanJoin OysterPriceSet009OKc27648 OysterPriceSet009OKc28032) (spanJoin OysterPriceSet009OKc28416 OysterPriceSet009OKc28800)) (spanJoin (spanJoin OysterPriceSet009OKc29184 OysterPriceSet009OKc29568) (spanJoin OysterPriceSet009OKc29952 OysterPriceSet009OKc30336)))
end K3.Oyster
