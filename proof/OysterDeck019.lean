import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck019OKc2736 : Span terminate 2736 2760:=spanProof terminate 2736 24 (by decide +kernel)
theorem OysterDeck019OKc2760 : Span terminate 2760 2784:=spanProof terminate 2760 24 (by decide +kernel)
theorem OysterDeck019OKc2784 : Span terminate 2784 2808:=spanProof terminate 2784 24 (by decide +kernel)
theorem OysterDeck019OKc2808 : Span terminate 2808 2832:=spanProof terminate 2808 24 (by decide +kernel)
theorem OysterDeck019OKc2832 : Span terminate 2832 2856:=spanProof terminate 2832 24 (by decide +kernel)
theorem OysterDeck019OKc2856 : Span terminate 2856 2880:=spanProof terminate 2856 24 (by decide +kernel)
theorem OysterDeck019OK : Span terminate 2736 2880:=(spanJoin (spanJoin OysterDeck019OKc2736 (spanJoin OysterDeck019OKc2760 OysterDeck019OKc2784)) (spanJoin OysterDeck019OKc2808 (spanJoin OysterDeck019OKc2832 OysterDeck019OKc2856)))
end K3.Oyster
