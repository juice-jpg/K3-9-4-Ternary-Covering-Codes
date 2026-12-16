import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck003OKc432 : Span terminate 432 456:=spanProof terminate 432 24 (by decide +kernel)
theorem OysterDeck003OKc456 : Span terminate 456 480:=spanProof terminate 456 24 (by decide +kernel)
theorem OysterDeck003OKc480 : Span terminate 480 504:=spanProof terminate 480 24 (by decide +kernel)
theorem OysterDeck003OKc504 : Span terminate 504 528:=spanProof terminate 504 24 (by decide +kernel)
theorem OysterDeck003OKc528 : Span terminate 528 552:=spanProof terminate 528 24 (by decide +kernel)
theorem OysterDeck003OKc552 : Span terminate 552 576:=spanProof terminate 552 24 (by decide +kernel)
theorem OysterDeck003OK : Span terminate 432 576:=(spanJoin (spanJoin OysterDeck003OKc432 (spanJoin OysterDeck003OKc456 OysterDeck003OKc480)) (spanJoin OysterDeck003OKc504 (spanJoin OysterDeck003OKc528 OysterDeck003OKc552)))
end K3.Oyster
