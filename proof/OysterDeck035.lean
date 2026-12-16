import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck035OKc5040 : Span terminate 5040 5064:=spanProof terminate 5040 24 (by decide +kernel)
theorem OysterDeck035OKc5064 : Span terminate 5064 5088:=spanProof terminate 5064 24 (by decide +kernel)
theorem OysterDeck035OKc5088 : Span terminate 5088 5112:=spanProof terminate 5088 24 (by decide +kernel)
theorem OysterDeck035OKc5112 : Span terminate 5112 5136:=spanProof terminate 5112 24 (by decide +kernel)
theorem OysterDeck035OKc5136 : Span terminate 5136 5160:=spanProof terminate 5136 24 (by decide +kernel)
theorem OysterDeck035OKc5160 : Span terminate 5160 5184:=spanProof terminate 5160 24 (by decide +kernel)
theorem OysterDeck035OK : Span terminate 5040 5184:=(spanJoin (spanJoin OysterDeck035OKc5040 (spanJoin OysterDeck035OKc5064 OysterDeck035OKc5088)) (spanJoin OysterDeck035OKc5112 (spanJoin OysterDeck035OKc5136 OysterDeck035OKc5160)))
end K3.Oyster
