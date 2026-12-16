import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck034OKc4896 : Span terminate 4896 4920:=spanProof terminate 4896 24 (by decide +kernel)
theorem OysterDeck034OKc4920 : Span terminate 4920 4944:=spanProof terminate 4920 24 (by decide +kernel)
theorem OysterDeck034OKc4944 : Span terminate 4944 4968:=spanProof terminate 4944 24 (by decide +kernel)
theorem OysterDeck034OKc4968 : Span terminate 4968 4992:=spanProof terminate 4968 24 (by decide +kernel)
theorem OysterDeck034OKc4992 : Span terminate 4992 5016:=spanProof terminate 4992 24 (by decide +kernel)
theorem OysterDeck034OKc5016 : Span terminate 5016 5040:=spanProof terminate 5016 24 (by decide +kernel)
theorem OysterDeck034OK : Span terminate 4896 5040:=(spanJoin (spanJoin OysterDeck034OKc4896 (spanJoin OysterDeck034OKc4920 OysterDeck034OKc4944)) (spanJoin OysterDeck034OKc4968 (spanJoin OysterDeck034OKc4992 OysterDeck034OKc5016)))
end K3.Oyster
