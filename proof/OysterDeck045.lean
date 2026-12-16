import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck045OKc6480 : Span terminate 6480 6504:=spanProof terminate 6480 24 (by decide +kernel)
theorem OysterDeck045OKc6504 : Span terminate 6504 6528:=spanProof terminate 6504 24 (by decide +kernel)
theorem OysterDeck045OKc6528 : Span terminate 6528 6552:=spanProof terminate 6528 24 (by decide +kernel)
theorem OysterDeck045OKc6552 : Span terminate 6552 6576:=spanProof terminate 6552 24 (by decide +kernel)
theorem OysterDeck045OKc6576 : Span terminate 6576 6600:=spanProof terminate 6576 24 (by decide +kernel)
theorem OysterDeck045OKc6600 : Span terminate 6600 6624:=spanProof terminate 6600 24 (by decide +kernel)
theorem OysterDeck045OK : Span terminate 6480 6624:=(spanJoin (spanJoin OysterDeck045OKc6480 (spanJoin OysterDeck045OKc6504 OysterDeck045OKc6528)) (spanJoin OysterDeck045OKc6552 (spanJoin OysterDeck045OKc6576 OysterDeck045OKc6600)))
end K3.Oyster
