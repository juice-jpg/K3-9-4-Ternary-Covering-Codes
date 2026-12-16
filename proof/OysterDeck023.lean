import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck023OKc3312 : Span terminate 3312 3336:=spanProof terminate 3312 24 (by decide +kernel)
theorem OysterDeck023OKc3336 : Span terminate 3336 3360:=spanProof terminate 3336 24 (by decide +kernel)
theorem OysterDeck023OKc3360 : Span terminate 3360 3384:=spanProof terminate 3360 24 (by decide +kernel)
theorem OysterDeck023OKc3384 : Span terminate 3384 3408:=spanProof terminate 3384 24 (by decide +kernel)
theorem OysterDeck023OKc3408 : Span terminate 3408 3432:=spanProof terminate 3408 24 (by decide +kernel)
theorem OysterDeck023OKc3432 : Span terminate 3432 3456:=spanProof terminate 3432 24 (by decide +kernel)
theorem OysterDeck023OK : Span terminate 3312 3456:=(spanJoin (spanJoin OysterDeck023OKc3312 (spanJoin OysterDeck023OKc3336 OysterDeck023OKc3360)) (spanJoin OysterDeck023OKc3384 (spanJoin OysterDeck023OKc3408 OysterDeck023OKc3432)))
end K3.Oyster
