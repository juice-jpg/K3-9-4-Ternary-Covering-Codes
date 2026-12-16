import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck060OKc8640 : Span terminate 8640 8664:=spanProof terminate 8640 24 (by decide +kernel)
theorem OysterDeck060OKc8664 : Span terminate 8664 8688:=spanProof terminate 8664 24 (by decide +kernel)
theorem OysterDeck060OKc8688 : Span terminate 8688 8712:=spanProof terminate 8688 24 (by decide +kernel)
theorem OysterDeck060OKc8712 : Span terminate 8712 8736:=spanProof terminate 8712 24 (by decide +kernel)
theorem OysterDeck060OKc8736 : Span terminate 8736 8760:=spanProof terminate 8736 24 (by decide +kernel)
theorem OysterDeck060OKc8760 : Span terminate 8760 8784:=spanProof terminate 8760 24 (by decide +kernel)
theorem OysterDeck060OK : Span terminate 8640 8784:=(spanJoin (spanJoin OysterDeck060OKc8640 (spanJoin OysterDeck060OKc8664 OysterDeck060OKc8688)) (spanJoin OysterDeck060OKc8712 (spanJoin OysterDeck060OKc8736 OysterDeck060OKc8760)))
end K3.Oyster
