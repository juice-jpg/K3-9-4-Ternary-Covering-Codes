import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck017OKc2448 : Span terminate 2448 2472:=spanProof terminate 2448 24 (by decide +kernel)
theorem OysterDeck017OKc2472 : Span terminate 2472 2496:=spanProof terminate 2472 24 (by decide +kernel)
theorem OysterDeck017OKc2496 : Span terminate 2496 2520:=spanProof terminate 2496 24 (by decide +kernel)
theorem OysterDeck017OKc2520 : Span terminate 2520 2544:=spanProof terminate 2520 24 (by decide +kernel)
theorem OysterDeck017OKc2544 : Span terminate 2544 2568:=spanProof terminate 2544 24 (by decide +kernel)
theorem OysterDeck017OKc2568 : Span terminate 2568 2592:=spanProof terminate 2568 24 (by decide +kernel)
theorem OysterDeck017OK : Span terminate 2448 2592:=(spanJoin (spanJoin OysterDeck017OKc2448 (spanJoin OysterDeck017OKc2472 OysterDeck017OKc2496)) (spanJoin OysterDeck017OKc2520 (spanJoin OysterDeck017OKc2544 OysterDeck017OKc2568)))
end K3.Oyster
