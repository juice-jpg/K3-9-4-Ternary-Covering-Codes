import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck061OKc8784 : Span terminate 8784 8808:=spanProof terminate 8784 24 (by decide +kernel)
theorem OysterDeck061OKc8808 : Span terminate 8808 8832:=spanProof terminate 8808 24 (by decide +kernel)
theorem OysterDeck061OKc8832 : Span terminate 8832 8856:=spanProof terminate 8832 24 (by decide +kernel)
theorem OysterDeck061OKc8856 : Span terminate 8856 8880:=spanProof terminate 8856 24 (by decide +kernel)
theorem OysterDeck061OKc8880 : Span terminate 8880 8904:=spanProof terminate 8880 24 (by decide +kernel)
theorem OysterDeck061OKc8904 : Span terminate 8904 8928:=spanProof terminate 8904 24 (by decide +kernel)
theorem OysterDeck061OK : Span terminate 8784 8928:=(spanJoin (spanJoin OysterDeck061OKc8784 (spanJoin OysterDeck061OKc8808 OysterDeck061OKc8832)) (spanJoin OysterDeck061OKc8856 (spanJoin OysterDeck061OKc8880 OysterDeck061OKc8904)))
end K3.Oyster
