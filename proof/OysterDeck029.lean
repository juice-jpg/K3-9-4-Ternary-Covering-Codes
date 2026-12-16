import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck029OKc4176 : Span terminate 4176 4200:=spanProof terminate 4176 24 (by decide +kernel)
theorem OysterDeck029OKc4200 : Span terminate 4200 4224:=spanProof terminate 4200 24 (by decide +kernel)
theorem OysterDeck029OKc4224 : Span terminate 4224 4248:=spanProof terminate 4224 24 (by decide +kernel)
theorem OysterDeck029OKc4248 : Span terminate 4248 4272:=spanProof terminate 4248 24 (by decide +kernel)
theorem OysterDeck029OKc4272 : Span terminate 4272 4296:=spanProof terminate 4272 24 (by decide +kernel)
theorem OysterDeck029OKc4296 : Span terminate 4296 4320:=spanProof terminate 4296 24 (by decide +kernel)
theorem OysterDeck029OK : Span terminate 4176 4320:=(spanJoin (spanJoin OysterDeck029OKc4176 (spanJoin OysterDeck029OKc4200 OysterDeck029OKc4224)) (spanJoin OysterDeck029OKc4248 (spanJoin OysterDeck029OKc4272 OysterDeck029OKc4296)))
end K3.Oyster
