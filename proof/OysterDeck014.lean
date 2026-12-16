import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck014OKc2016 : Span terminate 2016 2040:=spanProof terminate 2016 24 (by decide +kernel)
theorem OysterDeck014OKc2040 : Span terminate 2040 2064:=spanProof terminate 2040 24 (by decide +kernel)
theorem OysterDeck014OKc2064 : Span terminate 2064 2088:=spanProof terminate 2064 24 (by decide +kernel)
theorem OysterDeck014OKc2088 : Span terminate 2088 2112:=spanProof terminate 2088 24 (by decide +kernel)
theorem OysterDeck014OKc2112 : Span terminate 2112 2136:=spanProof terminate 2112 24 (by decide +kernel)
theorem OysterDeck014OKc2136 : Span terminate 2136 2160:=spanProof terminate 2136 24 (by decide +kernel)
theorem OysterDeck014OK : Span terminate 2016 2160:=(spanJoin (spanJoin OysterDeck014OKc2016 (spanJoin OysterDeck014OKc2040 OysterDeck014OKc2064)) (spanJoin OysterDeck014OKc2088 (spanJoin OysterDeck014OKc2112 OysterDeck014OKc2136)))
end K3.Oyster
