import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck044OKc6336 : Span terminate 6336 6360:=spanProof terminate 6336 24 (by decide +kernel)
theorem OysterDeck044OKc6360 : Span terminate 6360 6384:=spanProof terminate 6360 24 (by decide +kernel)
theorem OysterDeck044OKc6384 : Span terminate 6384 6408:=spanProof terminate 6384 24 (by decide +kernel)
theorem OysterDeck044OKc6408 : Span terminate 6408 6432:=spanProof terminate 6408 24 (by decide +kernel)
theorem OysterDeck044OKc6432 : Span terminate 6432 6456:=spanProof terminate 6432 24 (by decide +kernel)
theorem OysterDeck044OKc6456 : Span terminate 6456 6480:=spanProof terminate 6456 24 (by decide +kernel)
theorem OysterDeck044OK : Span terminate 6336 6480:=(spanJoin (spanJoin OysterDeck044OKc6336 (spanJoin OysterDeck044OKc6360 OysterDeck044OKc6384)) (spanJoin OysterDeck044OKc6408 (spanJoin OysterDeck044OKc6432 OysterDeck044OKc6456)))
end K3.Oyster
