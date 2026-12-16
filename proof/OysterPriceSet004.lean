import OysterCoupons
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterPriceSet004OKc12288 : Span ticket 12288 12672:=spanProof ticket 12288 384 (by decide +kernel)
theorem OysterPriceSet004OKc12672 : Span ticket 12672 13056:=spanProof ticket 12672 384 (by decide +kernel)
theorem OysterPriceSet004OKc13056 : Span ticket 13056 13440:=spanProof ticket 13056 384 (by decide +kernel)
theorem OysterPriceSet004OKc13440 : Span ticket 13440 13824:=spanProof ticket 13440 384 (by decide +kernel)
theorem OysterPriceSet004OKc13824 : Span ticket 13824 14208:=spanProof ticket 13824 384 (by decide +kernel)
theorem OysterPriceSet004OKc14208 : Span ticket 14208 14592:=spanProof ticket 14208 384 (by decide +kernel)
theorem OysterPriceSet004OKc14592 : Span ticket 14592 14976:=spanProof ticket 14592 384 (by decide +kernel)
theorem OysterPriceSet004OKc14976 : Span ticket 14976 15360:=spanProof ticket 14976 384 (by decide +kernel)
theorem OysterPriceSet004OK : Span ticket 12288 15360:=(spanJoin (spanJoin (spanJoin OysterPriceSet004OKc12288 OysterPriceSet004OKc12672) (spanJoin OysterPriceSet004OKc13056 OysterPriceSet004OKc13440)) (spanJoin (spanJoin OysterPriceSet004OKc13824 OysterPriceSet004OKc14208) (spanJoin OysterPriceSet004OKc14592 OysterPriceSet004OKc14976)))
end K3.Oyster
