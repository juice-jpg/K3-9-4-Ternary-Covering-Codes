import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck030OKc4320 : Span terminate 4320 4344:=spanProof terminate 4320 24 (by decide +kernel)
theorem OysterDeck030OKc4344 : Span terminate 4344 4368:=spanProof terminate 4344 24 (by decide +kernel)
theorem OysterDeck030OKc4368 : Span terminate 4368 4392:=spanProof terminate 4368 24 (by decide +kernel)
theorem OysterDeck030OKc4392 : Span terminate 4392 4416:=spanProof terminate 4392 24 (by decide +kernel)
theorem OysterDeck030OKc4416 : Span terminate 4416 4440:=spanProof terminate 4416 24 (by decide +kernel)
theorem OysterDeck030OKc4440 : Span terminate 4440 4464:=spanProof terminate 4440 24 (by decide +kernel)
theorem OysterDeck030OK : Span terminate 4320 4464:=(spanJoin (spanJoin OysterDeck030OKc4320 (spanJoin OysterDeck030OKc4344 OysterDeck030OKc4368)) (spanJoin OysterDeck030OKc4392 (spanJoin OysterDeck030OKc4416 OysterDeck030OKc4440)))
end K3.Oyster
