import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck026OKc3744 : Span terminate 3744 3768:=spanProof terminate 3744 24 (by decide +kernel)
theorem OysterDeck026OKc3768 : Span terminate 3768 3792:=spanProof terminate 3768 24 (by decide +kernel)
theorem OysterDeck026OKc3792 : Span terminate 3792 3816:=spanProof terminate 3792 24 (by decide +kernel)
theorem OysterDeck026OKc3816 : Span terminate 3816 3840:=spanProof terminate 3816 24 (by decide +kernel)
theorem OysterDeck026OKc3840 : Span terminate 3840 3864:=spanProof terminate 3840 24 (by decide +kernel)
theorem OysterDeck026OKc3864 : Span terminate 3864 3888:=spanProof terminate 3864 24 (by decide +kernel)
theorem OysterDeck026OK : Span terminate 3744 3888:=(spanJoin (spanJoin OysterDeck026OKc3744 (spanJoin OysterDeck026OKc3768 OysterDeck026OKc3792)) (spanJoin OysterDeck026OKc3816 (spanJoin OysterDeck026OKc3840 OysterDeck026OKc3864)))
end K3.Oyster
