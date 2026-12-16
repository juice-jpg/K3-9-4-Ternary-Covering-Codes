import OysterCoupons
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterPriceSet005OKc15360 : Span ticket 15360 15744:=spanProof ticket 15360 384 (by decide +kernel)
theorem OysterPriceSet005OKc15744 : Span ticket 15744 16128:=spanProof ticket 15744 384 (by decide +kernel)
theorem OysterPriceSet005OKc16128 : Span ticket 16128 16512:=spanProof ticket 16128 384 (by decide +kernel)
theorem OysterPriceSet005OKc16512 : Span ticket 16512 16896:=spanProof ticket 16512 384 (by decide +kernel)
theorem OysterPriceSet005OKc16896 : Span ticket 16896 17280:=spanProof ticket 16896 384 (by decide +kernel)
theorem OysterPriceSet005OKc17280 : Span ticket 17280 17664:=spanProof ticket 17280 384 (by decide +kernel)
theorem OysterPriceSet005OKc17664 : Span ticket 17664 18048:=spanProof ticket 17664 384 (by decide +kernel)
theorem OysterPriceSet005OKc18048 : Span ticket 18048 18432:=spanProof ticket 18048 384 (by decide +kernel)
theorem OysterPriceSet005OK : Span ticket 15360 18432:=(spanJoin (spanJoin (spanJoin OysterPriceSet005OKc15360 OysterPriceSet005OKc15744) (spanJoin OysterPriceSet005OKc16128 OysterPriceSet005OKc16512)) (spanJoin (spanJoin OysterPriceSet005OKc16896 OysterPriceSet005OKc17280) (spanJoin OysterPriceSet005OKc17664 OysterPriceSet005OKc18048)))
end K3.Oyster
