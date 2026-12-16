import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck024OKc3456 : Span terminate 3456 3480:=spanProof terminate 3456 24 (by decide +kernel)
theorem OysterDeck024OKc3480 : Span terminate 3480 3504:=spanProof terminate 3480 24 (by decide +kernel)
theorem OysterDeck024OKc3504 : Span terminate 3504 3528:=spanProof terminate 3504 24 (by decide +kernel)
theorem OysterDeck024OKc3528 : Span terminate 3528 3552:=spanProof terminate 3528 24 (by decide +kernel)
theorem OysterDeck024OKc3552 : Span terminate 3552 3576:=spanProof terminate 3552 24 (by decide +kernel)
theorem OysterDeck024OKc3576 : Span terminate 3576 3600:=spanProof terminate 3576 24 (by decide +kernel)
theorem OysterDeck024OK : Span terminate 3456 3600:=(spanJoin (spanJoin OysterDeck024OKc3456 (spanJoin OysterDeck024OKc3480 OysterDeck024OKc3504)) (spanJoin OysterDeck024OKc3528 (spanJoin OysterDeck024OKc3552 OysterDeck024OKc3576)))
end K3.Oyster
