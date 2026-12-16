import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck055OKc7920 : Span terminate 7920 7944:=spanProof terminate 7920 24 (by decide +kernel)
theorem OysterDeck055OKc7944 : Span terminate 7944 7968:=spanProof terminate 7944 24 (by decide +kernel)
theorem OysterDeck055OKc7968 : Span terminate 7968 7992:=spanProof terminate 7968 24 (by decide +kernel)
theorem OysterDeck055OKc7992 : Span terminate 7992 8016:=spanProof terminate 7992 24 (by decide +kernel)
theorem OysterDeck055OKc8016 : Span terminate 8016 8040:=spanProof terminate 8016 24 (by decide +kernel)
theorem OysterDeck055OKc8040 : Span terminate 8040 8064:=spanProof terminate 8040 24 (by decide +kernel)
theorem OysterDeck055OK : Span terminate 7920 8064:=(spanJoin (spanJoin OysterDeck055OKc7920 (spanJoin OysterDeck055OKc7944 OysterDeck055OKc7968)) (spanJoin OysterDeck055OKc7992 (spanJoin OysterDeck055OKc8016 OysterDeck055OKc8040)))
end K3.Oyster
