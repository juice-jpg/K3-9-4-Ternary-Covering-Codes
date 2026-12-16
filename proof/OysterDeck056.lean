import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck056OKc8064 : Span terminate 8064 8088:=spanProof terminate 8064 24 (by decide +kernel)
theorem OysterDeck056OKc8088 : Span terminate 8088 8112:=spanProof terminate 8088 24 (by decide +kernel)
theorem OysterDeck056OKc8112 : Span terminate 8112 8136:=spanProof terminate 8112 24 (by decide +kernel)
theorem OysterDeck056OKc8136 : Span terminate 8136 8160:=spanProof terminate 8136 24 (by decide +kernel)
theorem OysterDeck056OKc8160 : Span terminate 8160 8184:=spanProof terminate 8160 24 (by decide +kernel)
theorem OysterDeck056OKc8184 : Span terminate 8184 8208:=spanProof terminate 8184 24 (by decide +kernel)
theorem OysterDeck056OK : Span terminate 8064 8208:=(spanJoin (spanJoin OysterDeck056OKc8064 (spanJoin OysterDeck056OKc8088 OysterDeck056OKc8112)) (spanJoin OysterDeck056OKc8136 (spanJoin OysterDeck056OKc8160 OysterDeck056OKc8184)))
end K3.Oyster
