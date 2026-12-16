import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck047OKc6768 : Span terminate 6768 6792:=spanProof terminate 6768 24 (by decide +kernel)
theorem OysterDeck047OKc6792 : Span terminate 6792 6816:=spanProof terminate 6792 24 (by decide +kernel)
theorem OysterDeck047OKc6816 : Span terminate 6816 6840:=spanProof terminate 6816 24 (by decide +kernel)
theorem OysterDeck047OKc6840 : Span terminate 6840 6864:=spanProof terminate 6840 24 (by decide +kernel)
theorem OysterDeck047OKc6864 : Span terminate 6864 6888:=spanProof terminate 6864 24 (by decide +kernel)
theorem OysterDeck047OKc6888 : Span terminate 6888 6912:=spanProof terminate 6888 24 (by decide +kernel)
theorem OysterDeck047OK : Span terminate 6768 6912:=(spanJoin (spanJoin OysterDeck047OKc6768 (spanJoin OysterDeck047OKc6792 OysterDeck047OKc6816)) (spanJoin OysterDeck047OKc6840 (spanJoin OysterDeck047OKc6864 OysterDeck047OKc6888)))
end K3.Oyster
