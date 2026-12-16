import OysterCoupons
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterPriceSet014OKc43008 : Span ticket 43008 43392:=spanProof ticket 43008 384 (by decide +kernel)
theorem OysterPriceSet014OKc43392 : Span ticket 43392 43776:=spanProof ticket 43392 384 (by decide +kernel)
theorem OysterPriceSet014OKc43776 : Span ticket 43776 44160:=spanProof ticket 43776 384 (by decide +kernel)
theorem OysterPriceSet014OKc44160 : Span ticket 44160 44544:=spanProof ticket 44160 384 (by decide +kernel)
theorem OysterPriceSet014OKc44544 : Span ticket 44544 44928:=spanProof ticket 44544 384 (by decide +kernel)
theorem OysterPriceSet014OKc44928 : Span ticket 44928 45312:=spanProof ticket 44928 384 (by decide +kernel)
theorem OysterPriceSet014OKc45312 : Span ticket 45312 45362:=spanProof ticket 45312 50 (by decide +kernel)
theorem OysterPriceSet014OK : Span ticket 43008 45362:=(spanJoin (spanJoin OysterPriceSet014OKc43008 (spanJoin OysterPriceSet014OKc43392 OysterPriceSet014OKc43776)) (spanJoin (spanJoin OysterPriceSet014OKc44160 OysterPriceSet014OKc44544) (spanJoin OysterPriceSet014OKc44928 OysterPriceSet014OKc45312)))
end K3.Oyster
