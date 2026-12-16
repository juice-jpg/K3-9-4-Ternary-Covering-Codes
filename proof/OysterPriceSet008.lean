import OysterCoupons
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterPriceSet008OKc24576 : Span ticket 24576 24960:=spanProof ticket 24576 384 (by decide +kernel)
theorem OysterPriceSet008OKc24960 : Span ticket 24960 25344:=spanProof ticket 24960 384 (by decide +kernel)
theorem OysterPriceSet008OKc25344 : Span ticket 25344 25728:=spanProof ticket 25344 384 (by decide +kernel)
theorem OysterPriceSet008OKc25728 : Span ticket 25728 26112:=spanProof ticket 25728 384 (by decide +kernel)
theorem OysterPriceSet008OKc26112 : Span ticket 26112 26496:=spanProof ticket 26112 384 (by decide +kernel)
theorem OysterPriceSet008OKc26496 : Span ticket 26496 26880:=spanProof ticket 26496 384 (by decide +kernel)
theorem OysterPriceSet008OKc26880 : Span ticket 26880 27264:=spanProof ticket 26880 384 (by decide +kernel)
theorem OysterPriceSet008OKc27264 : Span ticket 27264 27648:=spanProof ticket 27264 384 (by decide +kernel)
theorem OysterPriceSet008OK : Span ticket 24576 27648:=(spanJoin (spanJoin (spanJoin OysterPriceSet008OKc24576 OysterPriceSet008OKc24960) (spanJoin OysterPriceSet008OKc25344 OysterPriceSet008OKc25728)) (spanJoin (spanJoin OysterPriceSet008OKc26112 OysterPriceSet008OKc26496) (spanJoin OysterPriceSet008OKc26880 OysterPriceSet008OKc27264)))
end K3.Oyster
