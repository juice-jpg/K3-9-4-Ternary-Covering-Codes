import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck064OKc9216 : Span terminate 9216 9240:=spanProof terminate 9216 24 (by decide +kernel)
theorem OysterDeck064OKc9240 : Span terminate 9240 9264:=spanProof terminate 9240 24 (by decide +kernel)
theorem OysterDeck064OKc9264 : Span terminate 9264 9288:=spanProof terminate 9264 24 (by decide +kernel)
theorem OysterDeck064OKc9288 : Span terminate 9288 9312:=spanProof terminate 9288 24 (by decide +kernel)
theorem OysterDeck064OKc9312 : Span terminate 9312 9336:=spanProof terminate 9312 24 (by decide +kernel)
theorem OysterDeck064OKc9336 : Span terminate 9336 9351:=spanProof terminate 9336 15 (by decide +kernel)
theorem OysterDeck064OK : Span terminate 9216 9351:=(spanJoin (spanJoin OysterDeck064OKc9216 (spanJoin OysterDeck064OKc9240 OysterDeck064OKc9264)) (spanJoin OysterDeck064OKc9288 (spanJoin OysterDeck064OKc9312 OysterDeck064OKc9336)))
end K3.Oyster
