import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck013OKc1872 : Span terminate 1872 1896:=spanProof terminate 1872 24 (by decide +kernel)
theorem OysterDeck013OKc1896 : Span terminate 1896 1920:=spanProof terminate 1896 24 (by decide +kernel)
theorem OysterDeck013OKc1920 : Span terminate 1920 1944:=spanProof terminate 1920 24 (by decide +kernel)
theorem OysterDeck013OKc1944 : Span terminate 1944 1968:=spanProof terminate 1944 24 (by decide +kernel)
theorem OysterDeck013OKc1968 : Span terminate 1968 1992:=spanProof terminate 1968 24 (by decide +kernel)
theorem OysterDeck013OKc1992 : Span terminate 1992 2016:=spanProof terminate 1992 24 (by decide +kernel)
theorem OysterDeck013OK : Span terminate 1872 2016:=(spanJoin (spanJoin OysterDeck013OKc1872 (spanJoin OysterDeck013OKc1896 OysterDeck013OKc1920)) (spanJoin OysterDeck013OKc1944 (spanJoin OysterDeck013OKc1968 OysterDeck013OKc1992)))
end K3.Oyster
