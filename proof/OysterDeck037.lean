import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck037OKc5328 : Span terminate 5328 5352:=spanProof terminate 5328 24 (by decide +kernel)
theorem OysterDeck037OKc5352 : Span terminate 5352 5376:=spanProof terminate 5352 24 (by decide +kernel)
theorem OysterDeck037OKc5376 : Span terminate 5376 5400:=spanProof terminate 5376 24 (by decide +kernel)
theorem OysterDeck037OKc5400 : Span terminate 5400 5424:=spanProof terminate 5400 24 (by decide +kernel)
theorem OysterDeck037OKc5424 : Span terminate 5424 5448:=spanProof terminate 5424 24 (by decide +kernel)
theorem OysterDeck037OKc5448 : Span terminate 5448 5472:=spanProof terminate 5448 24 (by decide +kernel)
theorem OysterDeck037OK : Span terminate 5328 5472:=(spanJoin (spanJoin OysterDeck037OKc5328 (spanJoin OysterDeck037OKc5352 OysterDeck037OKc5376)) (spanJoin OysterDeck037OKc5400 (spanJoin OysterDeck037OKc5424 OysterDeck037OKc5448)))
end K3.Oyster
