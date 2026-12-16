import OysterCoupons
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterPriceSet013OKc39936 : Span ticket 39936 40320:=spanProof ticket 39936 384 (by decide +kernel)
theorem OysterPriceSet013OKc40320 : Span ticket 40320 40704:=spanProof ticket 40320 384 (by decide +kernel)
theorem OysterPriceSet013OKc40704 : Span ticket 40704 41088:=spanProof ticket 40704 384 (by decide +kernel)
theorem OysterPriceSet013OKc41088 : Span ticket 41088 41472:=spanProof ticket 41088 384 (by decide +kernel)
theorem OysterPriceSet013OKc41472 : Span ticket 41472 41856:=spanProof ticket 41472 384 (by decide +kernel)
theorem OysterPriceSet013OKc41856 : Span ticket 41856 42240:=spanProof ticket 41856 384 (by decide +kernel)
theorem OysterPriceSet013OKc42240 : Span ticket 42240 42624:=spanProof ticket 42240 384 (by decide +kernel)
theorem OysterPriceSet013OKc42624 : Span ticket 42624 43008:=spanProof ticket 42624 384 (by decide +kernel)
theorem OysterPriceSet013OK : Span ticket 39936 43008:=(spanJoin (spanJoin (spanJoin OysterPriceSet013OKc39936 OysterPriceSet013OKc40320) (spanJoin OysterPriceSet013OKc40704 OysterPriceSet013OKc41088)) (spanJoin (spanJoin OysterPriceSet013OKc41472 OysterPriceSet013OKc41856) (spanJoin OysterPriceSet013OKc42240 OysterPriceSet013OKc42624)))
end K3.Oyster
