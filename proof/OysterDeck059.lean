import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck059OKc8496 : Span terminate 8496 8520:=spanProof terminate 8496 24 (by decide +kernel)
theorem OysterDeck059OKc8520 : Span terminate 8520 8544:=spanProof terminate 8520 24 (by decide +kernel)
theorem OysterDeck059OKc8544 : Span terminate 8544 8568:=spanProof terminate 8544 24 (by decide +kernel)
theorem OysterDeck059OKc8568 : Span terminate 8568 8592:=spanProof terminate 8568 24 (by decide +kernel)
theorem OysterDeck059OKc8592 : Span terminate 8592 8616:=spanProof terminate 8592 24 (by decide +kernel)
theorem OysterDeck059OKc8616 : Span terminate 8616 8640:=spanProof terminate 8616 24 (by decide +kernel)
theorem OysterDeck059OK : Span terminate 8496 8640:=(spanJoin (spanJoin OysterDeck059OKc8496 (spanJoin OysterDeck059OKc8520 OysterDeck059OKc8544)) (spanJoin OysterDeck059OKc8568 (spanJoin OysterDeck059OKc8592 OysterDeck059OKc8616)))
end K3.Oyster
