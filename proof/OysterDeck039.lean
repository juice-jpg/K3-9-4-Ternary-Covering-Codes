import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck039OKc5616 : Span terminate 5616 5640:=spanProof terminate 5616 24 (by decide +kernel)
theorem OysterDeck039OKc5640 : Span terminate 5640 5664:=spanProof terminate 5640 24 (by decide +kernel)
theorem OysterDeck039OKc5664 : Span terminate 5664 5688:=spanProof terminate 5664 24 (by decide +kernel)
theorem OysterDeck039OKc5688 : Span terminate 5688 5712:=spanProof terminate 5688 24 (by decide +kernel)
theorem OysterDeck039OKc5712 : Span terminate 5712 5736:=spanProof terminate 5712 24 (by decide +kernel)
theorem OysterDeck039OKc5736 : Span terminate 5736 5760:=spanProof terminate 5736 24 (by decide +kernel)
theorem OysterDeck039OK : Span terminate 5616 5760:=(spanJoin (spanJoin OysterDeck039OKc5616 (spanJoin OysterDeck039OKc5640 OysterDeck039OKc5664)) (spanJoin OysterDeck039OKc5688 (spanJoin OysterDeck039OKc5712 OysterDeck039OKc5736)))
end K3.Oyster
