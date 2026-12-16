import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck005OKc720 : Span terminate 720 744:=spanProof terminate 720 24 (by decide +kernel)
theorem OysterDeck005OKc744 : Span terminate 744 768:=spanProof terminate 744 24 (by decide +kernel)
theorem OysterDeck005OKc768 : Span terminate 768 792:=spanProof terminate 768 24 (by decide +kernel)
theorem OysterDeck005OKc792 : Span terminate 792 816:=spanProof terminate 792 24 (by decide +kernel)
theorem OysterDeck005OKc816 : Span terminate 816 840:=spanProof terminate 816 24 (by decide +kernel)
theorem OysterDeck005OKc840 : Span terminate 840 864:=spanProof terminate 840 24 (by decide +kernel)
theorem OysterDeck005OK : Span terminate 720 864:=(spanJoin (spanJoin OysterDeck005OKc720 (spanJoin OysterDeck005OKc744 OysterDeck005OKc768)) (spanJoin OysterDeck005OKc792 (spanJoin OysterDeck005OKc816 OysterDeck005OKc840)))
end K3.Oyster
