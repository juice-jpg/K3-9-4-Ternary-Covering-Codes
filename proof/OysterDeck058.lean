import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck058OKc8352 : Span terminate 8352 8376:=spanProof terminate 8352 24 (by decide +kernel)
theorem OysterDeck058OKc8376 : Span terminate 8376 8400:=spanProof terminate 8376 24 (by decide +kernel)
theorem OysterDeck058OKc8400 : Span terminate 8400 8424:=spanProof terminate 8400 24 (by decide +kernel)
theorem OysterDeck058OKc8424 : Span terminate 8424 8448:=spanProof terminate 8424 24 (by decide +kernel)
theorem OysterDeck058OKc8448 : Span terminate 8448 8472:=spanProof terminate 8448 24 (by decide +kernel)
theorem OysterDeck058OKc8472 : Span terminate 8472 8496:=spanProof terminate 8472 24 (by decide +kernel)
theorem OysterDeck058OK : Span terminate 8352 8496:=(spanJoin (spanJoin OysterDeck058OKc8352 (spanJoin OysterDeck058OKc8376 OysterDeck058OKc8400)) (spanJoin OysterDeck058OKc8424 (spanJoin OysterDeck058OKc8448 OysterDeck058OKc8472)))
end K3.Oyster
