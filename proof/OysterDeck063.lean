import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck063OKc9072 : Span terminate 9072 9096:=spanProof terminate 9072 24 (by decide +kernel)
theorem OysterDeck063OKc9096 : Span terminate 9096 9120:=spanProof terminate 9096 24 (by decide +kernel)
theorem OysterDeck063OKc9120 : Span terminate 9120 9144:=spanProof terminate 9120 24 (by decide +kernel)
theorem OysterDeck063OKc9144 : Span terminate 9144 9168:=spanProof terminate 9144 24 (by decide +kernel)
theorem OysterDeck063OKc9168 : Span terminate 9168 9192:=spanProof terminate 9168 24 (by decide +kernel)
theorem OysterDeck063OKc9192 : Span terminate 9192 9216:=spanProof terminate 9192 24 (by decide +kernel)
theorem OysterDeck063OK : Span terminate 9072 9216:=(spanJoin (spanJoin OysterDeck063OKc9072 (spanJoin OysterDeck063OKc9096 OysterDeck063OKc9120)) (spanJoin OysterDeck063OKc9144 (spanJoin OysterDeck063OKc9168 OysterDeck063OKc9192)))
end K3.Oyster
