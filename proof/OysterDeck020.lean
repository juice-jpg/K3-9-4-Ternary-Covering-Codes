import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck020OKc2880 : Span terminate 2880 2904:=spanProof terminate 2880 24 (by decide +kernel)
theorem OysterDeck020OKc2904 : Span terminate 2904 2928:=spanProof terminate 2904 24 (by decide +kernel)
theorem OysterDeck020OKc2928 : Span terminate 2928 2952:=spanProof terminate 2928 24 (by decide +kernel)
theorem OysterDeck020OKc2952 : Span terminate 2952 2976:=spanProof terminate 2952 24 (by decide +kernel)
theorem OysterDeck020OKc2976 : Span terminate 2976 3000:=spanProof terminate 2976 24 (by decide +kernel)
theorem OysterDeck020OKc3000 : Span terminate 3000 3024:=spanProof terminate 3000 24 (by decide +kernel)
theorem OysterDeck020OK : Span terminate 2880 3024:=(spanJoin (spanJoin OysterDeck020OKc2880 (spanJoin OysterDeck020OKc2904 OysterDeck020OKc2928)) (spanJoin OysterDeck020OKc2952 (spanJoin OysterDeck020OKc2976 OysterDeck020OKc3000)))
end K3.Oyster
