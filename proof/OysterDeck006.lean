import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck006OKc864 : Span terminate 864 888:=spanProof terminate 864 24 (by decide +kernel)
theorem OysterDeck006OKc888 : Span terminate 888 912:=spanProof terminate 888 24 (by decide +kernel)
theorem OysterDeck006OKc912 : Span terminate 912 936:=spanProof terminate 912 24 (by decide +kernel)
theorem OysterDeck006OKc936 : Span terminate 936 960:=spanProof terminate 936 24 (by decide +kernel)
theorem OysterDeck006OKc960 : Span terminate 960 984:=spanProof terminate 960 24 (by decide +kernel)
theorem OysterDeck006OKc984 : Span terminate 984 1008:=spanProof terminate 984 24 (by decide +kernel)
theorem OysterDeck006OK : Span terminate 864 1008:=(spanJoin (spanJoin OysterDeck006OKc864 (spanJoin OysterDeck006OKc888 OysterDeck006OKc912)) (spanJoin OysterDeck006OKc936 (spanJoin OysterDeck006OKc960 OysterDeck006OKc984)))
end K3.Oyster
