import OysterCoupons
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterPriceSet007OKc21504 : Span ticket 21504 21888:=spanProof ticket 21504 384 (by decide +kernel)
theorem OysterPriceSet007OKc21888 : Span ticket 21888 22272:=spanProof ticket 21888 384 (by decide +kernel)
theorem OysterPriceSet007OKc22272 : Span ticket 22272 22656:=spanProof ticket 22272 384 (by decide +kernel)
theorem OysterPriceSet007OKc22656 : Span ticket 22656 23040:=spanProof ticket 22656 384 (by decide +kernel)
theorem OysterPriceSet007OKc23040 : Span ticket 23040 23424:=spanProof ticket 23040 384 (by decide +kernel)
theorem OysterPriceSet007OKc23424 : Span ticket 23424 23808:=spanProof ticket 23424 384 (by decide +kernel)
theorem OysterPriceSet007OKc23808 : Span ticket 23808 24192:=spanProof ticket 23808 384 (by decide +kernel)
theorem OysterPriceSet007OKc24192 : Span ticket 24192 24576:=spanProof ticket 24192 384 (by decide +kernel)
theorem OysterPriceSet007OK : Span ticket 21504 24576:=(spanJoin (spanJoin (spanJoin OysterPriceSet007OKc21504 OysterPriceSet007OKc21888) (spanJoin OysterPriceSet007OKc22272 OysterPriceSet007OKc22656)) (spanJoin (spanJoin OysterPriceSet007OKc23040 OysterPriceSet007OKc23424) (spanJoin OysterPriceSet007OKc23808 OysterPriceSet007OKc24192)))
end K3.Oyster
