import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck062OKc8928 : Span terminate 8928 8952:=spanProof terminate 8928 24 (by decide +kernel)
theorem OysterDeck062OKc8952 : Span terminate 8952 8976:=spanProof terminate 8952 24 (by decide +kernel)
theorem OysterDeck062OKc8976 : Span terminate 8976 9000:=spanProof terminate 8976 24 (by decide +kernel)
theorem OysterDeck062OKc9000 : Span terminate 9000 9024:=spanProof terminate 9000 24 (by decide +kernel)
theorem OysterDeck062OKc9024 : Span terminate 9024 9048:=spanProof terminate 9024 24 (by decide +kernel)
theorem OysterDeck062OKc9048 : Span terminate 9048 9072:=spanProof terminate 9048 24 (by decide +kernel)
theorem OysterDeck062OK : Span terminate 8928 9072:=(spanJoin (spanJoin OysterDeck062OKc8928 (spanJoin OysterDeck062OKc8952 OysterDeck062OKc8976)) (spanJoin OysterDeck062OKc9000 (spanJoin OysterDeck062OKc9024 OysterDeck062OKc9048)))
end K3.Oyster
