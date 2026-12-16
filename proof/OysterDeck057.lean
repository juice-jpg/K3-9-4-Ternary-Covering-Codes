import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck057OKc8208 : Span terminate 8208 8232:=spanProof terminate 8208 24 (by decide +kernel)
theorem OysterDeck057OKc8232 : Span terminate 8232 8256:=spanProof terminate 8232 24 (by decide +kernel)
theorem OysterDeck057OKc8256 : Span terminate 8256 8280:=spanProof terminate 8256 24 (by decide +kernel)
theorem OysterDeck057OKc8280 : Span terminate 8280 8304:=spanProof terminate 8280 24 (by decide +kernel)
theorem OysterDeck057OKc8304 : Span terminate 8304 8328:=spanProof terminate 8304 24 (by decide +kernel)
theorem OysterDeck057OKc8328 : Span terminate 8328 8352:=spanProof terminate 8328 24 (by decide +kernel)
theorem OysterDeck057OK : Span terminate 8208 8352:=(spanJoin (spanJoin OysterDeck057OKc8208 (spanJoin OysterDeck057OKc8232 OysterDeck057OKc8256)) (spanJoin OysterDeck057OKc8280 (spanJoin OysterDeck057OKc8304 OysterDeck057OKc8328)))
end K3.Oyster
