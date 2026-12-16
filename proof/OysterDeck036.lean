import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck036OKc5184 : Span terminate 5184 5208:=spanProof terminate 5184 24 (by decide +kernel)
theorem OysterDeck036OKc5208 : Span terminate 5208 5232:=spanProof terminate 5208 24 (by decide +kernel)
theorem OysterDeck036OKc5232 : Span terminate 5232 5256:=spanProof terminate 5232 24 (by decide +kernel)
theorem OysterDeck036OKc5256 : Span terminate 5256 5280:=spanProof terminate 5256 24 (by decide +kernel)
theorem OysterDeck036OKc5280 : Span terminate 5280 5304:=spanProof terminate 5280 24 (by decide +kernel)
theorem OysterDeck036OKc5304 : Span terminate 5304 5328:=spanProof terminate 5304 24 (by decide +kernel)
theorem OysterDeck036OK : Span terminate 5184 5328:=(spanJoin (spanJoin OysterDeck036OKc5184 (spanJoin OysterDeck036OKc5208 OysterDeck036OKc5232)) (spanJoin OysterDeck036OKc5256 (spanJoin OysterDeck036OKc5280 OysterDeck036OKc5304)))
end K3.Oyster
