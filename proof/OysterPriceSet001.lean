import OysterCoupons
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterPriceSet001OKc3072 : Span ticket 3072 3456:=spanProof ticket 3072 384 (by decide +kernel)
theorem OysterPriceSet001OKc3456 : Span ticket 3456 3840:=spanProof ticket 3456 384 (by decide +kernel)
theorem OysterPriceSet001OKc3840 : Span ticket 3840 4224:=spanProof ticket 3840 384 (by decide +kernel)
theorem OysterPriceSet001OKc4224 : Span ticket 4224 4608:=spanProof ticket 4224 384 (by decide +kernel)
theorem OysterPriceSet001OKc4608 : Span ticket 4608 4992:=spanProof ticket 4608 384 (by decide +kernel)
theorem OysterPriceSet001OKc4992 : Span ticket 4992 5376:=spanProof ticket 4992 384 (by decide +kernel)
theorem OysterPriceSet001OKc5376 : Span ticket 5376 5760:=spanProof ticket 5376 384 (by decide +kernel)
theorem OysterPriceSet001OKc5760 : Span ticket 5760 6144:=spanProof ticket 5760 384 (by decide +kernel)
theorem OysterPriceSet001OK : Span ticket 3072 6144:=(spanJoin (spanJoin (spanJoin OysterPriceSet001OKc3072 OysterPriceSet001OKc3456) (spanJoin OysterPriceSet001OKc3840 OysterPriceSet001OKc4224)) (spanJoin (spanJoin OysterPriceSet001OKc4608 OysterPriceSet001OKc4992) (spanJoin OysterPriceSet001OKc5376 OysterPriceSet001OKc5760)))
end K3.Oyster
