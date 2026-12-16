import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck041OKc5904 : Span terminate 5904 5928:=spanProof terminate 5904 24 (by decide +kernel)
theorem OysterDeck041OKc5928 : Span terminate 5928 5952:=spanProof terminate 5928 24 (by decide +kernel)
theorem OysterDeck041OKc5952 : Span terminate 5952 5976:=spanProof terminate 5952 24 (by decide +kernel)
theorem OysterDeck041OKc5976 : Span terminate 5976 6000:=spanProof terminate 5976 24 (by decide +kernel)
theorem OysterDeck041OKc6000 : Span terminate 6000 6024:=spanProof terminate 6000 24 (by decide +kernel)
theorem OysterDeck041OKc6024 : Span terminate 6024 6048:=spanProof terminate 6024 24 (by decide +kernel)
theorem OysterDeck041OK : Span terminate 5904 6048:=(spanJoin (spanJoin OysterDeck041OKc5904 (spanJoin OysterDeck041OKc5928 OysterDeck041OKc5952)) (spanJoin OysterDeck041OKc5976 (spanJoin OysterDeck041OKc6000 OysterDeck041OKc6024)))
end K3.Oyster
