import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck001OKc144 : Span terminate 144 168:=spanProof terminate 144 24 (by decide +kernel)
theorem OysterDeck001OKc168 : Span terminate 168 192:=spanProof terminate 168 24 (by decide +kernel)
theorem OysterDeck001OKc192 : Span terminate 192 216:=spanProof terminate 192 24 (by decide +kernel)
theorem OysterDeck001OKc216 : Span terminate 216 240:=spanProof terminate 216 24 (by decide +kernel)
theorem OysterDeck001OKc240 : Span terminate 240 264:=spanProof terminate 240 24 (by decide +kernel)
theorem OysterDeck001OKc264 : Span terminate 264 288:=spanProof terminate 264 24 (by decide +kernel)
theorem OysterDeck001OK : Span terminate 144 288:=(spanJoin (spanJoin OysterDeck001OKc144 (spanJoin OysterDeck001OKc168 OysterDeck001OKc192)) (spanJoin OysterDeck001OKc216 (spanJoin OysterDeck001OKc240 OysterDeck001OKc264)))
end K3.Oyster
