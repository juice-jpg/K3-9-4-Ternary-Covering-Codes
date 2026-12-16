import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck031OKc4464 : Span terminate 4464 4488:=spanProof terminate 4464 24 (by decide +kernel)
theorem OysterDeck031OKc4488 : Span terminate 4488 4512:=spanProof terminate 4488 24 (by decide +kernel)
theorem OysterDeck031OKc4512 : Span terminate 4512 4536:=spanProof terminate 4512 24 (by decide +kernel)
theorem OysterDeck031OKc4536 : Span terminate 4536 4560:=spanProof terminate 4536 24 (by decide +kernel)
theorem OysterDeck031OKc4560 : Span terminate 4560 4584:=spanProof terminate 4560 24 (by decide +kernel)
theorem OysterDeck031OKc4584 : Span terminate 4584 4608:=spanProof terminate 4584 24 (by decide +kernel)
theorem OysterDeck031OK : Span terminate 4464 4608:=(spanJoin (spanJoin OysterDeck031OKc4464 (spanJoin OysterDeck031OKc4488 OysterDeck031OKc4512)) (spanJoin OysterDeck031OKc4536 (spanJoin OysterDeck031OKc4560 OysterDeck031OKc4584)))
end K3.Oyster
