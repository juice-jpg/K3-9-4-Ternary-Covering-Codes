import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck015OKc2160 : Span terminate 2160 2184:=spanProof terminate 2160 24 (by decide +kernel)
theorem OysterDeck015OKc2184 : Span terminate 2184 2208:=spanProof terminate 2184 24 (by decide +kernel)
theorem OysterDeck015OKc2208 : Span terminate 2208 2232:=spanProof terminate 2208 24 (by decide +kernel)
theorem OysterDeck015OKc2232 : Span terminate 2232 2256:=spanProof terminate 2232 24 (by decide +kernel)
theorem OysterDeck015OKc2256 : Span terminate 2256 2280:=spanProof terminate 2256 24 (by decide +kernel)
theorem OysterDeck015OKc2280 : Span terminate 2280 2304:=spanProof terminate 2280 24 (by decide +kernel)
theorem OysterDeck015OK : Span terminate 2160 2304:=(spanJoin (spanJoin OysterDeck015OKc2160 (spanJoin OysterDeck015OKc2184 OysterDeck015OKc2208)) (spanJoin OysterDeck015OKc2232 (spanJoin OysterDeck015OKc2256 OysterDeck015OKc2280)))
end K3.Oyster
