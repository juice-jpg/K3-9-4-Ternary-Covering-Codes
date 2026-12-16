import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck016OKc2304 : Span terminate 2304 2328:=spanProof terminate 2304 24 (by decide +kernel)
theorem OysterDeck016OKc2328 : Span terminate 2328 2352:=spanProof terminate 2328 24 (by decide +kernel)
theorem OysterDeck016OKc2352 : Span terminate 2352 2376:=spanProof terminate 2352 24 (by decide +kernel)
theorem OysterDeck016OKc2376 : Span terminate 2376 2400:=spanProof terminate 2376 24 (by decide +kernel)
theorem OysterDeck016OKc2400 : Span terminate 2400 2424:=spanProof terminate 2400 24 (by decide +kernel)
theorem OysterDeck016OKc2424 : Span terminate 2424 2448:=spanProof terminate 2424 24 (by decide +kernel)
theorem OysterDeck016OK : Span terminate 2304 2448:=(spanJoin (spanJoin OysterDeck016OKc2304 (spanJoin OysterDeck016OKc2328 OysterDeck016OKc2352)) (spanJoin OysterDeck016OKc2376 (spanJoin OysterDeck016OKc2400 OysterDeck016OKc2424)))
end K3.Oyster
