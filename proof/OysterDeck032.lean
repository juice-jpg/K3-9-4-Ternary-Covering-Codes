import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck032OKc4608 : Span terminate 4608 4632:=spanProof terminate 4608 24 (by decide +kernel)
theorem OysterDeck032OKc4632 : Span terminate 4632 4656:=spanProof terminate 4632 24 (by decide +kernel)
theorem OysterDeck032OKc4656 : Span terminate 4656 4680:=spanProof terminate 4656 24 (by decide +kernel)
theorem OysterDeck032OKc4680 : Span terminate 4680 4704:=spanProof terminate 4680 24 (by decide +kernel)
theorem OysterDeck032OKc4704 : Span terminate 4704 4728:=spanProof terminate 4704 24 (by decide +kernel)
theorem OysterDeck032OKc4728 : Span terminate 4728 4752:=spanProof terminate 4728 24 (by decide +kernel)
theorem OysterDeck032OK : Span terminate 4608 4752:=(spanJoin (spanJoin OysterDeck032OKc4608 (spanJoin OysterDeck032OKc4632 OysterDeck032OKc4656)) (spanJoin OysterDeck032OKc4680 (spanJoin OysterDeck032OKc4704 OysterDeck032OKc4728)))
end K3.Oyster
