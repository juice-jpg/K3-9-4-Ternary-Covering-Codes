import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck002OKc288 : Span terminate 288 312:=spanProof terminate 288 24 (by decide +kernel)
theorem OysterDeck002OKc312 : Span terminate 312 336:=spanProof terminate 312 24 (by decide +kernel)
theorem OysterDeck002OKc336 : Span terminate 336 360:=spanProof terminate 336 24 (by decide +kernel)
theorem OysterDeck002OKc360 : Span terminate 360 384:=spanProof terminate 360 24 (by decide +kernel)
theorem OysterDeck002OKc384 : Span terminate 384 408:=spanProof terminate 384 24 (by decide +kernel)
theorem OysterDeck002OKc408 : Span terminate 408 432:=spanProof terminate 408 24 (by decide +kernel)
theorem OysterDeck002OK : Span terminate 288 432:=(spanJoin (spanJoin OysterDeck002OKc288 (spanJoin OysterDeck002OKc312 OysterDeck002OKc336)) (spanJoin OysterDeck002OKc360 (spanJoin OysterDeck002OKc384 OysterDeck002OKc408)))
end K3.Oyster
