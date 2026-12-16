import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck050OKc7200 : Span terminate 7200 7224:=spanProof terminate 7200 24 (by decide +kernel)
theorem OysterDeck050OKc7224 : Span terminate 7224 7248:=spanProof terminate 7224 24 (by decide +kernel)
theorem OysterDeck050OKc7248 : Span terminate 7248 7272:=spanProof terminate 7248 24 (by decide +kernel)
theorem OysterDeck050OKc7272 : Span terminate 7272 7296:=spanProof terminate 7272 24 (by decide +kernel)
theorem OysterDeck050OKc7296 : Span terminate 7296 7320:=spanProof terminate 7296 24 (by decide +kernel)
theorem OysterDeck050OKc7320 : Span terminate 7320 7344:=spanProof terminate 7320 24 (by decide +kernel)
theorem OysterDeck050OK : Span terminate 7200 7344:=(spanJoin (spanJoin OysterDeck050OKc7200 (spanJoin OysterDeck050OKc7224 OysterDeck050OKc7248)) (spanJoin OysterDeck050OKc7272 (spanJoin OysterDeck050OKc7296 OysterDeck050OKc7320)))
end K3.Oyster
