import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck052OKc7488 : Span terminate 7488 7512:=spanProof terminate 7488 24 (by decide +kernel)
theorem OysterDeck052OKc7512 : Span terminate 7512 7536:=spanProof terminate 7512 24 (by decide +kernel)
theorem OysterDeck052OKc7536 : Span terminate 7536 7560:=spanProof terminate 7536 24 (by decide +kernel)
theorem OysterDeck052OKc7560 : Span terminate 7560 7584:=spanProof terminate 7560 24 (by decide +kernel)
theorem OysterDeck052OKc7584 : Span terminate 7584 7608:=spanProof terminate 7584 24 (by decide +kernel)
theorem OysterDeck052OKc7608 : Span terminate 7608 7632:=spanProof terminate 7608 24 (by decide +kernel)
theorem OysterDeck052OK : Span terminate 7488 7632:=(spanJoin (spanJoin OysterDeck052OKc7488 (spanJoin OysterDeck052OKc7512 OysterDeck052OKc7536)) (spanJoin OysterDeck052OKc7560 (spanJoin OysterDeck052OKc7584 OysterDeck052OKc7608)))
end K3.Oyster
