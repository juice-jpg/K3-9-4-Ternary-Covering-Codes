import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck043OKc6192 : Span terminate 6192 6216:=spanProof terminate 6192 24 (by decide +kernel)
theorem OysterDeck043OKc6216 : Span terminate 6216 6240:=spanProof terminate 6216 24 (by decide +kernel)
theorem OysterDeck043OKc6240 : Span terminate 6240 6264:=spanProof terminate 6240 24 (by decide +kernel)
theorem OysterDeck043OKc6264 : Span terminate 6264 6288:=spanProof terminate 6264 24 (by decide +kernel)
theorem OysterDeck043OKc6288 : Span terminate 6288 6312:=spanProof terminate 6288 24 (by decide +kernel)
theorem OysterDeck043OKc6312 : Span terminate 6312 6336:=spanProof terminate 6312 24 (by decide +kernel)
theorem OysterDeck043OK : Span terminate 6192 6336:=(spanJoin (spanJoin OysterDeck043OKc6192 (spanJoin OysterDeck043OKc6216 OysterDeck043OKc6240)) (spanJoin OysterDeck043OKc6264 (spanJoin OysterDeck043OKc6288 OysterDeck043OKc6312)))
end K3.Oyster
