import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck038OKc5472 : Span terminate 5472 5496:=spanProof terminate 5472 24 (by decide +kernel)
theorem OysterDeck038OKc5496 : Span terminate 5496 5520:=spanProof terminate 5496 24 (by decide +kernel)
theorem OysterDeck038OKc5520 : Span terminate 5520 5544:=spanProof terminate 5520 24 (by decide +kernel)
theorem OysterDeck038OKc5544 : Span terminate 5544 5568:=spanProof terminate 5544 24 (by decide +kernel)
theorem OysterDeck038OKc5568 : Span terminate 5568 5592:=spanProof terminate 5568 24 (by decide +kernel)
theorem OysterDeck038OKc5592 : Span terminate 5592 5616:=spanProof terminate 5592 24 (by decide +kernel)
theorem OysterDeck038OK : Span terminate 5472 5616:=(spanJoin (spanJoin OysterDeck038OKc5472 (spanJoin OysterDeck038OKc5496 OysterDeck038OKc5520)) (spanJoin OysterDeck038OKc5544 (spanJoin OysterDeck038OKc5568 OysterDeck038OKc5592)))
end K3.Oyster
